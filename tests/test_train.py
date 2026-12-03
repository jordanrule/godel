import unittest

from train import encode


class Tokenizer:
    eos_token_id = 99

    def apply_chat_template(self, messages, tokenize, add_generation_prompt):
        assert tokenize and add_generation_prompt
        return [1, 2, 3]

    def __call__(self, text, add_special_tokens):
        assert not add_special_tokens
        return {"input_ids": [4, 5]}


class TrainingTests(unittest.TestCase):
    def test_completion_only_labels_and_eos(self):
        ids, labels = encode(Tokenizer(), {"id": "a", "input": "input", "output": "answer"}, 6)
        self.assertEqual(ids, [1, 2, 3, 4, 5, 99])
        self.assertEqual(labels, [-100, -100, -100, 4, 5, 99])

    def test_oversize_proof_is_rejected_not_truncated(self):
        with self.assertRaises(ValueError):
            encode(Tokenizer(), {"id": "a", "input": "input", "output": "answer"}, 5)


if __name__ == "__main__":
    unittest.main()
