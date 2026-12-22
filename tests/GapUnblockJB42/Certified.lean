import GapUnblockJB42.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB42.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB42 "article.tex" using GapUnblockJB42.Proofs
