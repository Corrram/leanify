import GapHomotopyCompositionDiagrams.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHomotopyCompositionDiagrams.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHomotopyCompositionDiagrams "article.tex" using GapHomotopyCompositionDiagrams.Proofs
