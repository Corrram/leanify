import GapUnblockJB394.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB394.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB394 "article.tex" using GapUnblockJB394.Proofs
