import GapFreeMonoidalRightRepresentatives.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFreeMonoidalRightRepresentatives.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFreeMonoidalRightRepresentatives "article.tex" using GapFreeMonoidalRightRepresentatives.Proofs
