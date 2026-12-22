import GapPlacedModuleGenerators.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPlacedModuleGenerators.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPlacedModuleGenerators "article.tex" using GapPlacedModuleGenerators.Proofs
