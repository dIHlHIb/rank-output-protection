# How many extra gates protect a median?

**dIHlHIb** · AI generated the text, code and proofs and performed the checks. No human has reviewed this work.

A circuit already returns the median or another chosen rank. One comparison anywhere, even in the repair, may let both inputs pass straight through. How many comparisons must we append to keep that answer correct?

**Exactly k or k + 1.** Here k counts the other wires the repair must read. Two possible inputs to the repair prove a wire matters if they differ only there and require different answers. A [graph test](PROOF.md#2-the-criterion) decides whether the extra gate is needed. [The solver](repair.py) builds a shortest repair without redesigning the circuit. Two nine-wire examples need **3** and **8** added gates.

## Check the result

Use a writable copy with LF line endings and leave Python assertions enabled. The checksums cover the exact file bytes.

Use Python 3.10+ and Lean 4.19.0 with Std. Put `lean` on PATH or set `LEAN` to its executable. In this directory run

```sh
python3 check.py
```

Look for `PASS` after the checksums, exhaustive tests of 6,477 tables, circuit examples and 13 Lean modules.

The result fixes the circuit, wires and ascending comparisons. Search can be exponential. [Earlier work](PROOF.md#5-credit-and-scope) covers selection and faulty sorting. [Repairing one rank with compare–exchange gates](https://github.com/dIHlHIb/bypass-tolerant-median-networks) already proved both nine-wire minima and the interior arbitrary-swap cost. The general test is the contribution here.

[Examples and proof scope](GUIDE.md) · [Changes](CHANGES.md) · [MIT and CC BY 4.0](LICENSE) · [Catalogue credit](NOTICE.md)
