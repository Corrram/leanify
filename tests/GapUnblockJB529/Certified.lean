import GapUnblockJB529.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB529.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB529 "article.tex" using GapUnblockJB529.Proofs
