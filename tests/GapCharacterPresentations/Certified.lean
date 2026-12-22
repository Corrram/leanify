import GapCharacterPresentations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCharacterPresentations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCharacterPresentations "article.tex" using GapCharacterPresentations.Proofs
