import GapUnblockJB1312.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1312.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1312 "article.tex" using GapUnblockJB1312.Proofs
