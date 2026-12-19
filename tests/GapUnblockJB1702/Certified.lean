import GapUnblockJB1702.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1702.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1702 "article.tex" using GapUnblockJB1702.Proofs
