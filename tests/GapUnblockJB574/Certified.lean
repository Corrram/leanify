import GapUnblockJB574.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB574.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB574 "article.tex" using GapUnblockJB574.Proofs
