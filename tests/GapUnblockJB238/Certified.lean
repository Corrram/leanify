import GapUnblockJB238.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB238.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB238 "article.tex" using GapUnblockJB238.Proofs
