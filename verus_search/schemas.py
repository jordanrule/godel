"""Final-answer grammars; R1's preceding reasoning remains unconstrained."""


def object_schema(properties):
    return {"type": "object", "additionalProperties": False,
            "required": list(properties), "properties": properties}


def plan_schema(branches):
    return object_schema({"actions": {
        "type": "array", "minItems": 1, "maxItems": branches,
        "items": object_schema({
            "instruction": {"type": "string", "minLength": 1},
            # llama.cpp does not enforce numeric bounds for arbitrary floats.
            "prior": {"type": "number", "enum": [0.2, 0.4, 0.6, 0.8, 1.0]},
        }),
    }})


def candidate_schema(source, whole=False):
    if whole:
        return object_schema({"source": {"type": "string", "minLength": 1}})
    lines = source.splitlines(keepends=True)
    anchors = set()
    if len(source) <= 8192:
        anchors.add(source)
    for start in range(len(lines)):
        for width in range(1, min(4, len(lines) - start) + 1):
            anchor = "".join(lines[start:start + width])
            if anchor.strip() and len(anchor) <= 1024 and source.count(anchor) == 1:
                anchors.add(anchor)
    if not anchors:
        anchors.add(source)
    return object_schema({"edits": {
        "type": "array", "minItems": 1, "maxItems": 1,
        "items": object_schema({
            "old": {"type": "string", "enum": sorted(anchors)},
            "new": {"type": "string"},
        }),
    }})


def hierarchy_schema(branches):
    names = [f"godel_subgoal_{i}" for i in range(branches)]
    return object_schema({
        "helpers": {"type": "array", "minItems": 1, "maxItems": branches,
                    "items": object_schema({
                        "name": {"type": "string", "enum": names},
                        "depends_on": {"type": "array", "maxItems": branches,
                                       "items": {"type": "string", "enum": names}},
                        "statement": {"type": "string", "minLength": 1},
                    })},
        "integration": {"type": "string", "minLength": 1},
    })
