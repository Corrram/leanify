import GapUnblockJB1425.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1425.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1425 "article.tex" using GapUnblockJB1425.Proofs
