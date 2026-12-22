import GapCofinalModuleSystems.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCofinalModuleSystems.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCofinalModuleSystems "article.tex" using GapCofinalModuleSystems.Proofs
