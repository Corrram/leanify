import GapUnblockJB83.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB83.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB83 "article.tex" using GapUnblockJB83.Proofs
