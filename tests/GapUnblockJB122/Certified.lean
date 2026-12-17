import GapUnblockJB122.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB122.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB122 "article.tex" using GapUnblockJB122.Proofs
