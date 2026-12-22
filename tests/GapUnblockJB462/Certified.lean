import GapUnblockJB462.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB462.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB462 "article.tex" using GapUnblockJB462.Proofs
