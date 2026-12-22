import GapUnblockJB555.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB555.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB555 "article.tex" using GapUnblockJB555.Proofs
