import GapUnblockJB2159.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2159.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2159 "article.tex" using GapUnblockJB2159.Proofs
