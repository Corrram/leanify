import GapUnblockJB1739.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1739.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1739 "article.tex" using GapUnblockJB1739.Proofs
