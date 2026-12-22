import GapUnblockJB424.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB424.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB424 "article.tex" using GapUnblockJB424.Proofs
