import GapUnblockJB430.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB430.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB430 "article.tex" using GapUnblockJB430.Proofs
