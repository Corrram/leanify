import GapGradedModuleElements.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGradedModuleElements.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGradedModuleElements "article.tex" using GapGradedModuleElements.Proofs
