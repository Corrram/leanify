import GapAbelianSquareSequences.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAbelianSquareSequences.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAbelianSquareSequences "article.tex" using GapAbelianSquareSequences.Proofs
