# Release notes

* [The proof](PROOF.md#1-model-and-reduction-to-two-weights) credits the two-weight and Hamming-distance arguments. [Credit and scope](PROOF.md#5-credit-and-scope) distinguishes the general criterion from the earlier exact costs and constructions.
* The [complete exchange table](PROOF.md#3-consequences) combines both weights. The checker tests each weight separately and checks how the cost of a two-cycle depends on the marked vertices.
* [The solver](repair.py) checks for built-in integers before combining indices into sets. It rejects booleans and floating-point indices.
* [The five-wire example](PROOF.md#4-examples-that-separate-the-cases) needs an unmarked neighbour to act in the shortest repair. Replay checks all 448 trials.
* [One command](README.md#check-the-result) verifies the manifest, checks the numerical examples and all test tables through five wires, and rebuilds the 13 Lean modules.
