import GapUnblockJB322.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB322.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB322 "article.tex" using GapUnblockJB322.Proofs
