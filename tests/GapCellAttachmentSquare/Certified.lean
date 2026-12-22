import GapCellAttachmentSquare.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCellAttachmentSquare.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCellAttachmentSquare "article.tex" using GapCellAttachmentSquare.Proofs
