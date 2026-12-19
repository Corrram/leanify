import GapUnblockJB2063.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2063.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2063 "article.tex" using GapUnblockJB2063.Proofs
