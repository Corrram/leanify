import GapUnblockJB1112.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1112.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1112 "article.tex" using GapUnblockJB1112.Proofs
