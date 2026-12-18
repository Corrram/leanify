import GapUnblockJB253.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB253.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB253 "article.tex" using GapUnblockJB253.Proofs
