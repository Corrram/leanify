import GapUnblockJB1264.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1264.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1264 "article.tex" using GapUnblockJB1264.Proofs
