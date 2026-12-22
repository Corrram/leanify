import GapUniquenessOfLatticeOperations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUniquenessOfLatticeOperations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUniquenessOfLatticeOperations "article.tex" using GapUniquenessOfLatticeOperations.Proofs
