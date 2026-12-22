import GapFormalPowerComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFormalPowerComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFormalPowerComponents "article.tex" using GapFormalPowerComponents.Proofs
