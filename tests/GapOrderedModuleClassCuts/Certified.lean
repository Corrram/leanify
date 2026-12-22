import GapOrderedModuleClassCuts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrderedModuleClassCuts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrderedModuleClassCuts "article.tex" using GapOrderedModuleClassCuts.Proofs
