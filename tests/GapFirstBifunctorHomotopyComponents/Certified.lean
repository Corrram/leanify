import GapFirstBifunctorHomotopyComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFirstBifunctorHomotopyComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFirstBifunctorHomotopyComponents "article.tex" using GapFirstBifunctorHomotopyComponents.Proofs
