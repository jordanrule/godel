verus! {
    impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
        proof fn lemma_serialize_injective(self: &Self, other: &Self) {
            reveal(T::is_marshalable);
            reveal(U::is_marshalable);
            reveal(T::ghost_serialize);
            reveal(U::ghost_serialize);
            reveal(Self::is_marshalable);
            reveal(Self::ghost_serialize);
            reveal(Self::view_equal);

            assert(self.0.is_marshalable());
            assert(self.1.is_marshalable());
            assert(other.0.is_marshalable());
            assert(other.1.is_marshalable());

            let s0 = self.0.ghost_serialize();
            let s1 = self.1.ghost_serialize();
            let o0 = other.0.ghost_serialize();
            let o1 = other.1.ghost_serialize();

            assert(s0 + s1 == o0 + o1) by {
                reveal(Self::ghost_serialize);
                assert(self.ghost_serialize() == other.ghost_serialize());
            }

            assert(s0 == o0 && s1 == o1) by {
                // Use injectivity of serialization for T and U
                self.0.lemma_serialize_injective(&other.0);
                self.1.lemma_serialize_injective(&other.1);
            }

            assert(self.0.view_equal(&other.0));
            assert(self.1.view_equal(&other.1));

            assert(self.view_equal(other));
        }
    }
}