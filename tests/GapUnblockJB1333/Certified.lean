import GapUnblockJB1333.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1333.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1333 "article.tex" using GapUnblockJB1333.Proofs
