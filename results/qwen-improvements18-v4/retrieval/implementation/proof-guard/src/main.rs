use quote::{quote, ToTokens};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use syn_verus::{Item, Signature};

#[derive(Default)]
struct Inventory {
    signatures: BTreeMap<String, Vec<String>>,
    proof_keys: BTreeSet<String>,
    structure: Vec<String>,
    library_entries: Vec<(String, String)>,
    function_items: BTreeMap<String, Vec<String>>,
}

fn add_signature(inventory: &mut Inventory, scope: &str, signature: &Signature, exported: bool) {
    let key = format!("{scope}::{}", signature.ident);
    if matches!(signature.mode, syn_verus::FnMode::Proof(_)) {
        inventory.proof_keys.insert(key.clone());
    }
    inventory
        .signatures
        .entry(key)
        .or_default()
        .push(signature.to_token_stream().to_string());
    if exported {
        inventory
            .library_entries
            .push((scope.to_string(), signature.to_token_stream().to_string()));
    }
}

fn record<T: ToTokens>(inventory: &mut Inventory, scope: &str, item: &T) {
    inventory
        .structure
        .push(format!("{scope}:{}", item.to_token_stream()));
}

fn collect_file(
    file: &syn_verus::File,
    scope: &str,
    inventory: &mut Inventory,
) -> Result<(), String> {
    inventory
        .structure
        .push(format!("{scope}:shebang:{:?}", file.shebang));
    for attr in &file.attrs {
        record(inventory, scope, attr);
    }
    collect(&file.items, scope, inventory)
}

fn collect(items: &[Item], scope: &str, inventory: &mut Inventory) -> Result<(), String> {
    for item in items {
        match item {
            Item::Fn(function) => {
                inventory
                    .function_items
                    .entry(format!("{scope}::{}", function.sig.ident))
                    .or_default()
                    .push(function.to_token_stream().to_string());
                add_signature(
                    inventory,
                    scope,
                    &function.sig,
                    matches!(function.vis, syn_verus::Visibility::Public(_)),
                );
            }
            Item::Impl(block) => {
                let mut header = block.clone();
                header.items.clear();
                record(inventory, scope, &header);
                let path = format!(
                    "{scope}::impl<{}> {} for {}",
                    block.generics.to_token_stream(),
                    block
                        .trait_
                        .as_ref()
                        .map(|(_, path, _)| path.to_token_stream().to_string())
                        .unwrap_or_default(),
                    block.self_ty.to_token_stream()
                );
                for item in &block.items {
                    if let syn_verus::ImplItem::Fn(function) = item {
                        inventory
                            .function_items
                            .entry(format!("{path}::{}", function.sig.ident))
                            .or_default()
                            .push(function.to_token_stream().to_string());
                        add_signature(
                            inventory,
                            &path,
                            &function.sig,
                            matches!(function.vis, syn_verus::Visibility::Public(_)),
                        );
                    } else {
                        record(inventory, &path, item);
                    }
                }
            }
            Item::Trait(block) => {
                let mut header = block.clone();
                header.items.clear();
                record(inventory, scope, &header);
                let path = format!("{scope}::trait {}", block.ident);
                for item in &block.items {
                    if let syn_verus::TraitItem::Fn(function) = item {
                        inventory
                            .function_items
                            .entry(format!("{path}::{}", function.sig.ident))
                            .or_default()
                            .push(function.to_token_stream().to_string());
                        add_signature(inventory, &path, &function.sig, false);
                    } else {
                        record(inventory, &path, item);
                    }
                }
            }
            Item::Mod(module) => {
                let mut header = module.clone();
                if let Some((_, items)) = &mut header.content {
                    items.clear();
                }
                record(inventory, scope, &header);
                if let Some((_, items)) = &module.content {
                    collect(items, &format!("{scope}::{}", module.ident), inventory)?;
                }
            }
            Item::Macro(item) if item.mac.path.is_ident("verus") => {
                let mut header = item.clone();
                header.mac.tokens = Default::default();
                record(inventory, scope, &header);
                let file: syn_verus::File = syn_verus::parse2(item.mac.tokens.clone())
                    .map_err(|error| format!("Parse error: {error}"))?;
                collect_file(&file, scope, inventory)?;
            }
            _ => record(inventory, scope, item),
        }
    }
    Ok(())
}

fn inventory(path: &PathBuf) -> Result<Inventory, String> {
    let text = std::fs::read_to_string(path).map_err(|error| error.to_string())?;
    let file = syn_verus::parse_file(&text).map_err(|error| format!("Parse error: {error}"))?;
    let mut inventory = Inventory::default();
    collect_file(&file, "", &mut inventory)?;
    for values in inventory.signatures.values_mut() {
        values.sort();
    }
    Ok(inventory)
}

// Prompt-only declarations. These stubs are never passed to the verifier.
fn context_declarations(items: &[Item], target: &str) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for item in items {
        match item {
            Item::Macro(mac) if mac.mac.path.is_ident("verus") => {
                let file: syn_verus::File = syn_verus::parse2(mac.mac.tokens.clone())
                    .map_err(|error| format!("Parse error: {error}"))?;
                for attr in &file.attrs {
                    out.push((String::new(), attr.to_token_stream().to_string()));
                }
                for (key, text) in context_declarations(&file.items, target)? {
                    let mut wrapper = mac.clone();
                    wrapper.mac.tokens = text
                        .parse()
                        .map_err(|error| format!("Parse error: {error}"))?;
                    out.push((key, wrapper.to_token_stream().to_string()));
                }
            }
            Item::Fn(function) => {
                let mut function = function.clone();
                if function.sig.ident != target
                    && !matches!(function.sig.mode, syn_verus::FnMode::Spec(_))
                {
                    function.block.stmts.clear();
                }
                out.push((
                    function.sig.ident.to_string(),
                    function.to_token_stream().to_string(),
                ));
            }
            Item::Impl(block) => {
                let mut header = block.clone();
                header.items.clear();
                for member in &block.items {
                    let mut wrapper = header.clone();
                    let mut member = member.clone();
                    let key = match &mut member {
                        syn_verus::ImplItem::Fn(function) => {
                            if function.sig.ident != target
                                && !matches!(function.sig.mode, syn_verus::FnMode::Spec(_))
                            {
                                function.block.stmts.clear();
                            }
                            function.sig.ident.to_string()
                        }
                        syn_verus::ImplItem::Type(item) => item.ident.to_string(),
                        syn_verus::ImplItem::Const(item) => item.ident.to_string(),
                        _ => String::new(),
                    };
                    wrapper.items.push(member);
                    out.push((key, wrapper.to_token_stream().to_string()));
                }
            }
            Item::Mod(module) if module.content.is_some() => {
                for (key, text) in
                    context_declarations(&module.content.as_ref().unwrap().1, target)?
                {
                    let mut wrapper = module.clone();
                    wrapper.content.as_mut().unwrap().1.clear();
                    let tokens: syn_verus::File = syn_verus::parse_str(&text)
                        .map_err(|error| format!("Parse error: {error}"))?;
                    wrapper.content.as_mut().unwrap().1 = tokens.items;
                    out.push((key, wrapper.to_token_stream().to_string()));
                }
            }
            Item::Trait(block) => {
                let mut block = block.clone();
                for member in &mut block.items {
                    if let syn_verus::TraitItem::Fn(function) = member {
                        if function.sig.ident != target
                            && !matches!(function.sig.mode, syn_verus::FnMode::Spec(_))
                        {
                            if let Some(body) = &mut function.default {
                                body.stmts.clear();
                            }
                        }
                    }
                }
                out.push((block.ident.to_string(), block.to_token_stream().to_string()));
            }
            _ => {
                let key = match item {
                    Item::Struct(item) => item.ident.to_string(),
                    Item::Enum(item) => item.ident.to_string(),
                    Item::Type(item) => item.ident.to_string(),
                    Item::Const(item) => item.ident.to_string(),
                    Item::Static(item) => item.ident.to_string(),
                    _ => String::new(),
                };
                out.push((key, quote!(#item).to_string()));
            }
        }
    }
    Ok(out)
}

fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.len() == 3 && args[0] == "context" {
        let text = std::fs::read_to_string(&args[1]).map_err(|error| error.to_string())?;
        let file = syn_verus::parse_file(&text).map_err(|error| format!("Parse error: {error}"))?;
        let target = args[2].to_str().ok_or("Invalid target")?;
        for attr in &file.attrs {
            println!("\t{}", attr.to_token_stream());
        }
        for (key, text) in context_declarations(&file.items, target)? {
            println!("{key}\t{text}");
        }
        return Ok(());
    }
    if args.len() == 2 && args[0] == "index" {
        let library = inventory(&PathBuf::from(&args[1]))?;
        for (scope, signature) in library.library_entries {
            println!("{scope}\t{signature}");
        }
        return Ok(());
    }
    if args.len() == 3 && args[0] == "freeze-helpers" {
        let before = inventory(&PathBuf::from(&args[1]))?;
        let after = inventory(&PathBuf::from(&args[2]))?;
        for (key, body) in &before.function_items {
            if key
                .rsplit("::")
                .next()
                .unwrap_or("")
                .starts_with("godel_subgoal_")
                && after.function_items.get(key) != Some(body)
            {
                return Err(format!("Changed verified helper: {key}"));
            }
        }
        return Ok(());
    }
    if args.len() == 4 && args[0] == "extend-helper" {
        let before = inventory(&PathBuf::from(&args[1]))?;
        let after = inventory(&PathBuf::from(&args[2]))?;
        let name = args[3].to_str().ok_or("Invalid helper name")?;
        let key = format!("::{name}");
        if !name.starts_with("godel_subgoal_")
            || before.signatures.contains_key(&key)
            || !after.proof_keys.contains(&key)
            || after.function_items.get(&key).map(Vec::len) != Some(1)
        {
            return Err("Expected exactly one new root-level proof helper".into());
        }
        for (name, body) in &before.function_items {
            if after.function_items.get(name) != Some(body) {
                return Err(format!(
                    "Helper extraction changed existing function: {name}"
                ));
            }
        }
        for name in after.signatures.keys() {
            if !before.signatures.contains_key(name) && *name != key {
                return Err(format!("Unexpected extra helper: {name}"));
            }
        }
        return Ok(());
    }
    if args.len() != 3 || args[0] != "additions" {
        return Err(
            "Usage: proof-guard additions|freeze-helpers ORIGINAL.rs CANDIDATE.rs; \
                    proof-guard extend-helper ORIGINAL.rs CANDIDATE.rs NAME; \
                    proof-guard context SOURCE.rs TARGET; proof-guard index SOURCE.rs"
                .into(),
        );
    }
    let original = PathBuf::from(&args[1]);
    let candidate = PathBuf::from(&args[2]);
    let before = inventory(&original)?;
    let after = inventory(&candidate)?;
    // Freeze declarations/imports so newly appended aliases or spec definitions
    // cannot change the meaning of an otherwise text-identical specification.
    if before.structure != after.structure {
        return Err(
            "Changed or added non-proof declarations, imports, macros, or attributes".into(),
        );
    }
    // Lynette's proof-function comparison erases proof signatures. Preserve
    // complete signatures separately, including parameter types and generics.
    for (key, signatures) in &before.signatures {
        if after.signatures.get(key) != Some(signatures) {
            return Err(format!(
                "Changed or removed original function signature: {key}"
            ));
        }
    }
    for key in after.signatures.keys() {
        if !before.signatures.contains_key(key) && !after.proof_keys.contains(key) {
            return Err(format!("Only new proof functions are permitted: {key}"));
        }
    }
    let allowed = lynette::check_allowed_additions_only(original, candidate)
        .map_err(|error| error.to_string())?;
    if !allowed {
        return Err("Disallowed proof/program changes".into());
    }
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}
