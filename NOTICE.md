# Attribution and Licensing Scope

## Original Content (MIT License)

All original mathematical write-ups, Lean 4 formalizations (`lean/`), Python and Julia verification scripts (`probes/`, `baseline/`), and newly computed data/certificates (`results/`) in this repository are released under the [MIT License](LICENSE).

## Third-Party Materials (Excluded from MIT Relicensing)

Files under `sources/` contain reference snapshots and author-supplied verification scripts retained solely for exact provenance and reproducibility:

- `sources/bss_v2.html`: local HTML snapshot of V. Borovik, B. Sturmfels, and S. Sverrisdóttir, *Coupled Cluster Degree of the Grassmannian*, arXiv:2310.15474v2.
- `sources/mathrepo.html`, `sources/Theorem14verifications.ipynb`, `sources/verifyTheorem14functions.m2`, `sources/verify39.m2`: downloaded from the authors' MathRepo archive (`https://mathrepo.mis.mpg.de/CCdegreeGrassmannian/`), with SHA-256 digests recorded in `sources/downloads.json` and `baseline/sources.json`.

These third-party materials remain subject to their original copyright and licensing terms and are **not** relicensed under the repository's MIT License. External Julia, Python, Lean, and Mathlib dependencies retain their own respective licenses.

## AI-Assisted Research Disclosure

Contact: `CAOXIANYUE2020@gmail.com`. Large language models assisted with proof drafting, exact computation scripting, Lean 4 formalization, and documentation. Independent human peer review has not yet been performed.
