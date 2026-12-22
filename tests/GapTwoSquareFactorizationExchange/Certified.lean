import GapTwoSquareFactorizationExchange.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTwoSquareFactorizationExchange.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTwoSquareFactorizationExchange "article.tex" using GapTwoSquareFactorizationExchange.Proofs
