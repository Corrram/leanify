import GapUnblockJB47.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB47.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB47 "article.tex" using GapUnblockJB47.Proofs
