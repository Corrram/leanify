import GapUnblockJB2082.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2082.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2082 "article.tex" using GapUnblockJB2082.Proofs
