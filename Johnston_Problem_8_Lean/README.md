# The first negative values in Mertens’ third theorem for two real quadratic fields

**Latchezar P. Tomov · Daniel R. Johnston’s Problem 8**

At x = 2 and at x = 3 the Mertens product error for ℚ(√13) is positive. Try x = 5/2 and it is already negative. Before the first prime-ideal norm the product is one, and its logarithmic main term keeps growing. At x = 3 two prime ideals enter together and the product jumps to 9/4. The proof map lets you move the cutoff through the jump and inspect the Lean declaration for each step.

## Read or run the proof

- **Interactive map.** Open `index.html` directly in a browser, or visit the repository’s GitHub Pages site. The numerical examples, proof text and module sources are available offline in the HTML file.
- **Single-file Lean.** Open [Johnston_Problem_8_Live.lean](./Johnston_Problem_8_Live.lean) in VS Code with the Lean 4 extension. It collects the project’s proofs in dependency order and imports mathlib. The editor shows the proof state as you move through the file. Search for `theorem first_crossing_thirteen` or `theorem integer_primeIdeals_five` to go directly to a main result.
- **Browser editor.** On GitHub choose **Code → Codespaces → Create codespace**. Once setup finishes, open the single-file proof. The development container uses the project’s toolchain and mathlib versions.
- **Modular Lean.** [QuadraticMertens.lean](./QuadraticMertens.lean) collects the public results. [Audit.lean](./Audit.lean) prints the axioms used by 20 named declarations.

## Reproduce the checks

With elan installed, run the following in the repository root. The first run downloads the pinned dependencies.

```sh
lake exe cache get
lake build
lake env lean Johnston_Problem_8_Live.lean
lake env lean Audit.lean
python3 check.py
```

The project uses Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The independent rational calculation in `check.py` uses the Python standard library.

## What the formalization covers

Let t be the real cutoff and q the first norm of a prime ideal. The error is positive on [2,t), zero at t, negative on (t,q), and positive again at q. The strict negative set has infimum t. The two intervals contain no integers.

| Field | First negative interval (left endpoint shown approximately) | Product at the first jump | First integer with negative error | Product there |
| --- | --- | --- | ---: | --- |
| ℚ(√5) | (3.685768810485…, 4) | 4/3 | 28 | 43681/17280 |
| ℚ(√13) | (2.333070011801…, 3) | 9/4 | 16 | 13/4 |

| Mathematical step | Declaration in `QuadraticMertens` |
| --- | --- |
| No prime-ideal factor below the first jump | `five_product_one`, `thirteen_product_one` |
| Exact signs and infimum in each field | `first_crossing_five`, `first_crossing_thirteen` |
| Rational witnesses 15/4 and 5/2, and positive signs at the first jumps | `explicit_witnesses`, `positive_at_first_jumps` |
| Values of the ordered character sums and limits of the complex L-series | `Character.five_legendre_value`, `Character.thirteen_legendre_value`, `Character.five_LSeries_limit`, `Character.thirteen_LSeries_limit` |
| Enumeration of the actual prime ideals through 28 and 16 and signs at all integer cutoffs | `five_product_eq_local`, `thirteen_product_eq_local`, `integer_primeIdeals_five`, `integer_primeIdeals_thirteen` |
| Sufficient condition for a negative error at 2, given a product bound and a residue bound | `negative_at_two_of_large_residue` |

Lean proves the statements for the actual prime-ideal products with the explicit coefficients and verifies the two character limits. In the paper, the classical quadratic zeta factorization and the residue of the Riemann zeta function identify these constants with the Dedekind residues. The positive lower proportion in Chowla’s family uses the distribution theorem of Dahl and Lamzouri in the written proof. Sampling only at prime-ideal norms gives 8581 and 101 in the cited computations. These last two values lie beyond the integer ranges verified here in Lean.

## Sources

Lee Crossley publicly reported the real and integer cutoffs on 21 November 2026. Tomov’s independent working notes dated 23 November contain both proofs on pp. 8–9. The standalone manuscript was assembled on 26 November. The formalization reuses the Euler-constant estimate from the author’s work on Johnston’s Problem 14.

- [Johnston’s Problem 8, Comparative Prime Number Theory Problem List](https://arxiv.org/abs/2407.03530)
- [Crossley’s proof and calculations, archived v1.0.2](https://doi.org/10.5281/zenodo.24410877)
- [Tomov’s paper on Problem 14](https://doi.org/10.5281/zenodo.24510844) and [the reused Lean source](https://github.com/luchesart/Mertens-first-theorem/blob/414d0f1d3e01dfd66a2207dad87a18a7fc752e51/Mertens/EulerBound.lean)
- [Dahl and Lamzouri on Chowla’s family](https://arxiv.org/abs/1603.00889)

## Publish the map on GitHub Pages

Extract the ZIP and upload its contents to the root of your repository. Keep `index.html`, `lean-toolchain`, `lakefile.toml`, the Lean sources, and the `.devcontainer` folder together. In **Settings → Pages → Build and deployment**, choose **Deploy from a branch**, your branch, and **/(root)**. [GitHub Pages documentation](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site)
