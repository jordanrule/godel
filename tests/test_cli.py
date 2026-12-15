from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from verus_search.__main__ import main


class DoctorTests(unittest.TestCase):
    def test_doctor_checks_tools_library_and_models_without_generation(self):
        with tempfile.TemporaryDirectory() as tmp:
            config = Path(tmp) / "config.json"
            settings = {"request_timeout": 10, "library": "data/library-qwen-iterate"}
            config.write_text(json.dumps(settings))
            details = {"profile": {"id": "Qwen/test", "context_tokens": 262144},
                       "provider_endpoint": {"provider_name": "Amazon Bedrock",
                                             "quantization": "unknown"},
                       "concurrency": 2}
            output = StringIO()
            with patch("sys.argv", ["verus_search", "doctor", "--config", str(config)]), \
                 patch("verus_search.__main__.provenance") as tools, \
                 patch("verus_search.__main__.Library") as library, \
                 patch("verus_search.__main__.load_models", return_value=(
                     {}, {"coder": details})) as models, redirect_stdout(output):
                library.return_value.entries = [{}, {}]
                main()
            tools.assert_called_once_with(settings)
            models.assert_called_once_with(settings)
            value = json.loads(output.getvalue())
            self.assertEqual(value["status"], "ready")
            self.assertEqual(value["library_entries"], 2)
            self.assertEqual(value["models"]["coder"]["concurrency"], 2)
            self.assertEqual(value["models"]["coder"]["provider"], "Amazon Bedrock")

    def test_doctor_propagates_missing_dependencies_instead_of_claiming_ready(self):
        with tempfile.TemporaryDirectory() as tmp:
            config = Path(tmp) / "config.json"
            config.write_text("{}")
            with patch("sys.argv", ["verus_search", "doctor", "--config", str(config)]), \
                 patch("verus_search.__main__.provenance", side_effect=FileNotFoundError("verus")), \
                 patch("verus_search.__main__.load_models") as models:
                with self.assertRaises(FileNotFoundError):
                    main()
                models.assert_not_called()


if __name__ == "__main__":
    unittest.main()
