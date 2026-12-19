import GapDayConvolutionSquares.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDayConvolutionSquares.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDayConvolutionSquares "article.tex" using GapDayConvolutionSquares.Proofs
