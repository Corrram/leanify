import GapUnblockJB962.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB962.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB962 "article.tex" using GapUnblockJB962.Proofs
