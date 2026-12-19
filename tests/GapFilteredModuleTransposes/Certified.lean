import GapFilteredModuleTransposes.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFilteredModuleTransposes.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFilteredModuleTransposes "article.tex" using GapFilteredModuleTransposes.Proofs
