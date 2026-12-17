import GapUnblockJB130.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB130.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB130 "article.tex" using GapUnblockJB130.Proofs
