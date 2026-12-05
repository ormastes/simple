import json

arr = [{"id": i, "name": f"item_{i}", "val": (i * 37 + 13) % 1000, "ok": (i % 2 == 0)} for i in range(100)]
payload = json.dumps(arr, separators=(",", ":"))
total_bytes = 0
sum_vals = 0
for _ in range(20):
    parsed = json.loads(payload)
    for item in parsed:
        sum_vals += item["id"] + item["val"]
    out = json.dumps(parsed, separators=(",", ":"))
    total_bytes += len(out.encode("utf-8"))
print(f"json_chk={total_bytes},{sum_vals}")
