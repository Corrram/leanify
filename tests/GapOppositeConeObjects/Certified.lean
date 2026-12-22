import GapOppositeConeObjects.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOppositeConeObjects.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOppositeConeObjects "article.tex" using GapOppositeConeObjects.Proofs
