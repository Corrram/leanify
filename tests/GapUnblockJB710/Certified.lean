import GapUnblockJB710.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB710.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB710 "article.tex" using GapUnblockJB710.Proofs
