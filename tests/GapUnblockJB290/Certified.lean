import GapUnblockJB290.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB290.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB290 "article.tex" using GapUnblockJB290.Proofs
