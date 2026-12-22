import GapShortChainSquares.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShortChainSquares.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShortChainSquares "article.tex" using GapShortChainSquares.Proofs
