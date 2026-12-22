import GapAutomataLanguages.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAutomataLanguages.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAutomataLanguages "article.tex" using GapAutomataLanguages.Proofs
