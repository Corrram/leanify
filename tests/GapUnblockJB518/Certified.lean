import GapUnblockJB518.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB518.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB518 "article.tex" using GapUnblockJB518.Proofs
