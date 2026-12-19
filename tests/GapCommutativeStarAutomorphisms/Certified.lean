import GapCommutativeStarAutomorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommutativeStarAutomorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommutativeStarAutomorphisms "article.tex" using GapCommutativeStarAutomorphisms.Proofs
