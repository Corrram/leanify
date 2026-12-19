import GapScaledHomotopyComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapScaledHomotopyComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapScaledHomotopyComponents "article.tex" using GapScaledHomotopyComponents.Proofs
