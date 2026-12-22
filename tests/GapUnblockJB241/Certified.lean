import GapUnblockJB241.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB241.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB241 "article.tex" using GapUnblockJB241.Proofs
