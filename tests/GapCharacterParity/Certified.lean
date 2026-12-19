import GapCharacterParity.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCharacterParity.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCharacterParity "article.tex" using GapCharacterParity.Proofs
