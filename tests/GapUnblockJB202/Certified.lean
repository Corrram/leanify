import GapUnblockJB202.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB202.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB202 "article.tex" using GapUnblockJB202.Proofs
