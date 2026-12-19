import GapLeftArrowHomotopyDifference.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftArrowHomotopyDifference.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftArrowHomotopyDifference "article.tex" using GapLeftArrowHomotopyDifference.Proofs
